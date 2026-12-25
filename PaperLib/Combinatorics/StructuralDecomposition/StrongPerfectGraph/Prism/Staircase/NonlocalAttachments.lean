/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.AvoidedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.SeparatedBanisters
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterFromPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.MajorOnCrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# Nonlocal attachments to a maximal staircase

Let `F` be a connected set outside a maximal staircase whose attachments in the staircase are not
local. Then `F` contains a major vertex, a banister with no edges to `R₀`, or a path from a left or
right-star to a neighbour of `R₀`.

Take a minimal crossing path `f₁-⋯-f_k` in `F`. By symmetry it crosses from the side of `A`. If `f₁`
is not complete to `A`, then some vertex is major. Otherwise we may assume that `f₁` is a left-star.
If no vertex of the path has a neighbour in `B ∪ C`, then the path is the last outcome. If some
vertex has one, then stop at the first such vertex `w`. When this part of the path has no neighbour
on `R₀`, the vertex `w` is complete to `B`, and the part is a banister. When it has a neighbour on
`R₀`, it crosses, so it is the whole path. Then `f_k` sees `b₀`, the path is a banister, and it
could be added to the strip as a new rung, contrary to maximality.

## Main definitions

* `IsStarPath`: a path from a left-star to a neighbour of the banister

## Main results

* `major_or_banister_or_starPath_of_not_local`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ f : List V} {f₁ fk : V}

/-- The path `R` goes from the left-star `u` to a vertex `v` with a neighbour on `R₀` other than
`a₀`, and no vertex of `R` other than `u` has a neighbour in the strip. -/
structure IsStarPath (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (u : V) (R : List V)
    (v : V) : Prop where
  /-- The path goes from `u` to `v`. -/
  isPathFrom : IsPathFrom G R u v
  /-- The first vertex is a left-star. -/
  isLeftStar : IsLeftStar G A C B u
  /-- The last vertex has a neighbour on the banister other than `a₀`. -/
  exists_adj_banister : ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x
  /-- The other vertices are anticomplete to the strip. -/
  anticomplete : G.IsAntiCompleteBetween {w | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)

/-- Let `f` be a path outside a staircase from a left-star `f₁` to a vertex `w`. Suppose no vertex
other than `f₁` has a neighbour in `A ∪ C`, no vertex other than `w` has a neighbour in `B ∪ C`, and
`w` has one. If `f` has no neighbour on the banister, then `f` is a banister. -/
private theorem isBanister_of_no_adj_banister (hG : EvenPrismFree G)
    (hK : IsStaircase G A C B a₀ R₀ b₀) {w : V} (hf : IsPathFrom G f f₁ w)
    (hout : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀) (hf₁ : IsLeftStar G A C B f₁)
    (hA : ∀ x ∈ f, ∀ y ∈ A ∪ C, G.Adj x y → x = f₁) (hB : ∀ x ∈ f, ∀ y ∈ B ∪ C, G.Adj x y → x = w)
    (hw : ∃ y ∈ B ∪ C, G.Adj w y) (hno : ∀ x ∈ f, ∀ r ∈ R₀, ¬ G.Adj x r) :
    IsBanister G A C B f₁ f w := by
  have hS := hK.stepConnected
  obtain ⟨hf₁f, hwf⟩ := hf.ends_mem
  obtain ⟨y, hy, hwy⟩ := hw
  refine hf.isBanister (fun h => hf₁.anticomplete y hy (h ▸ hwy))
    (fun x hx h => hout x hx (Or.inr h)) hf₁.complete ?_ hA hB
  by_contra hcon
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hz, hb₂⟩ := hS.exists_step_adj_right ⟨y, hy, hwy⟩ hcon
  have hR₂ := hstep.rung₂
  -- The path sees both rungs of the step and not the banister, so it sees `b₂`.
  rcases (hK.isBanister.isPrism hstep).exists_adj_or_adj_ends (m := 0) (i := 1) (j := 2) hG
    (F := {x | x ∈ f}) (fun x hx => hstep.notMem_prism (hout x hx))
    hf.isPathList.connectedSet_setOf_mem (by decide) ⟨w, hwf, hz⟩
    ⟨f₁, hf₁f, a₂, hR₂.first_mem, hR₂.ends_ne hS.disjoint_left_right,
        hf₁.complete a₂ hR₂.left_mem⟩ with
    ⟨x, hx, r, hr, hxr⟩ | ⟨-, hadj⟩
  · exact hno x hx r hr hxr
  · obtain ⟨x, hx, hxb⟩ := (hadj 2 (by decide)).2
    exact hb₂ (hB x hx b₂ (Or.inl hR₂.right_mem) hxb ▸ hxb)

/-- Let `f` be a minimal path outside a maximal staircase that crosses from the side of `A`, and let
its first vertex be a left-star. If some vertex of `f` has a neighbour in `B ∪ C`, then `f` contains
a banister with no edges to `R₀`. -/
private theorem MinimalCrossingPath.exists_banister (hG : EvenPrismFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (h : MinimalCrossingPath G A C B a₀ R₀ b₀ f f₁ fk)
    (hf₁ : IsLeftStar G A C B f₁) (hBC : ∃ x ∈ f, ∃ y ∈ B ∪ C, G.Adj x y) :
    ∃ (v : V) (R : List V), (∀ w ∈ R, w ∈ f) ∧ IsBanister G A C B f₁ R v ∧
      ∀ w ∈ R, ∀ r ∈ R₀, ¬ G.Adj w r := by
  have hban := hK.isBanister
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  have hab₀ := hban.ends_ne ⟨a, ha⟩
  have hA : ∀ x ∈ f, ∀ y ∈ A ∪ C, G.Adj x y → x = f₁ := fun x hx y hy hxy =>
    (h.adj_left_iff x hx).1 ⟨y, hy, hxy⟩
  obtain ⟨L, w, hLf, hL, hLw⟩ := h.isPathFrom.exists_prefix_to_first hBC
  obtain ⟨hf₁L, hwL⟩ := hL.ends_mem
  obtain ⟨y, hy, hwy⟩ := (hLw w hwL).2 rfl
  by_cases hno : ∀ x ∈ L, ∀ r ∈ R₀, ¬ G.Adj x r
  · exact ⟨w, L, fun _ hx => hLf.subset hx, isBanister_of_no_adj_banister hG
      hK.toIsStaircase hL (fun x hx => h.notMem x (hLf.subset hx)) hf₁
      (fun x hx => hA x (hLf.subset hx))
      (fun x hx y hy hxy => (hLw x hx).1 ⟨y, hy, hxy⟩) ⟨y, hy, hwy⟩ hno, hno⟩
  exfalso
  push Not at hno
  obtain ⟨x, hx, r, hr, hxr⟩ := hno
  -- The part up to `w` crosses, so it is the whole path and `w = f_k`.
  have hall := h.minimal {x | x ∈ L} hLf.subset
    hL.isPathList.connectedSet_setOf_mem <| by
    by_cases hrb : r = b₀
    · exact Or.inl ⟨⟨f₁, hf₁L, a, Or.inl ha, hf₁.complete a ha⟩, x, hx, r, hr, hrb ▸ hab₀.symm, hxr⟩
    · exact Or.inr ⟨⟨_, hwL, y, hy, hwy⟩, x, hx, r, hr, hrb, hxr⟩
  obtain ⟨hf₁f, hfkf⟩ := h.isPathFrom.ends_mem
  obtain rfl : f = L := (h.isPathFrom.eq_of_isPrefix_of_mem hLf (hall fk hfkf)).symm
  obtain rfl : fk = w := (h.isPathFrom.ends_unique hL).2
  have hB : ∀ x ∈ f, ∀ y ∈ B ∪ C, G.Adj x y → x = fk := fun x hx y hy hxy =>
    (hLw x (hall x hx)).1 ⟨y, hy, hxy⟩
  have hne : f₁ ≠ fk := fun he => hf₁.anticomplete y hy (he ▸ hwy)
  -- The path without `f₁` does not cross, so `f_k` sees only `b₀` on the banister.
  have hfkb : ∀ z ∈ R₀, G.Adj fk z → z = b₀ := fun z hz hfz => by_contra fun hzb =>
    (h.minimal _ Set.sdiff_subset h.isPathFrom.connectedSet_sdiff_first
      (Or.inr ⟨⟨fk, ⟨hfkf, hne.symm⟩, y, hy, hwy⟩, fk, ⟨hfkf, hne.symm⟩, z, hz, hzb, hfz⟩)
      f₁ hf₁f).2 rfl
  obtain ⟨s, hs, hsa, hfs⟩ := (h.adj_banister_iff fk hfkf).2 rfl
  obtain rfl := hfkb s hs hfs
  have hbanf := hK.isBanister_of_adj_b₀ hG.isBerge hG.not_isEvenPrism h.isPathFrom hne h.notMem
    hf₁.complete hA hB (hy.elim (fun hyB => ⟨y, hyB, hwy⟩) fun hyC =>
      absurd (hA fk hfkf y (Or.inr hyC) hwy).symm hne)
    fun x hx => ⟨fun hsx => (h.adj_banister_iff x hx).1 ⟨s, hs, hsa, hsx.symm⟩,
      fun hx => hx ▸ hfs.symm⟩
  exact hK.false_of_separated hG.isBerge hG.not_isEvenPrism hbanf (fun p hp hpa q hq hqk =>
    ⟨fun hpq => h.notMem q hq (Or.inl (hpq ▸ hp)),
      fun hpq => hqk ((h.adj_banister_iff q hq).1 ⟨p, hp, hpa, hpq.symm⟩)⟩)
    fun z hz => ⟨fun hzf => hfkb z hz hzf.symm, fun hzb => hzb ▸ hfs.symm⟩

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be maximal, and let `F` be a connected set outside it whose attachments in the staircase
are not local. Then `F` contains a major vertex, or a banister `u-R-v` with no edges to `R₀`, or a
path `u-R-v` with no vertex other than `u` attached to the strip, where `u` is a left-star and `v`
has a neighbour in `R₀ \ a₀`, or `u` is a right-star and `v` has a neighbour in `R₀ \ b₀`. This is
statement 12.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem major_or_banister_or_starPath_of_not_local [Finite V] (hG : OneBreakerFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} (hFK : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hFconn : ConnectedSet G F)
    (hFloc : ¬ LocalForStaircase A C B a₀ R₀ b₀ (attachments G F (staircaseVertices A C B R₀))) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v ∧
      ∀ w ∈ R, ∀ r ∈ R₀, ¬ G.Adj w r) ∨
    ∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧
      (IsStarPath G A C B a₀ R₀ u R v ∨ IsStarPath G B C A b₀ R₀ u R v) := by
  -- The outcome for a path that crosses from the side of `A`.
  have key : ∀ {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}, MaximalStaircase G A C B a₀ R₀ b₀ →
      ∀ {f : List V} {f₁ fk : V}, MinimalCrossingPath G A C B a₀ R₀ b₀ f f₁ fk →
      (∃ w ∈ f, MajorForStaircase G A C B R₀ w) ∨
      (∃ (v : V) (R : List V), (∀ w ∈ R, w ∈ f) ∧ IsBanister G A C B f₁ R v ∧
        ∀ w ∈ R, ∀ r ∈ R₀, ¬ G.Adj w r) ∨ IsStarPath G A C B a₀ R₀ f₁ f fk := by
    intro A C B a₀ b₀ R₀ hK f f₁ fk h
    obtain ⟨hf₁f, hfkf⟩ := h.isPathFrom.ends_mem
    by_cases hf₁ : VertexComplete G f₁ A
    swap
    · exact Or.inl (h.exists_major hG.isBerge hG.not_appears hK hf₁)
    rcases isLeftStar_or_major_of_vertexComplete hG hK
      (h.notMem f₁ hf₁f) hf₁ with hstar | hmaj
    swap
    · exact Or.inl ⟨f₁, hf₁f, hmaj⟩
    by_cases hBC : ∃ x ∈ f, ∃ y ∈ B ∪ C, G.Adj x y
    · exact Or.inr (Or.inl (h.exists_banister hG.toEvenPrismFree hK hstar hBC))
    push Not at hBC
    refine Or.inr (Or.inr ⟨h.isPathFrom, hstar, (h.adj_banister_iff fk hfkf).2 rfl, ?_⟩)
    rintro x ⟨hx, hxf⟩ y ((hy | hy) | hy) hxy
    exacts [hxf ((h.adj_left_iff x hx).1 ⟨y, Or.inl hy, hxy⟩), hBC x hx y (Or.inl hy) hxy,
      hBC x hx y (Or.inr hy) hxy]
  obtain ⟨f, f₁, fk, hfF, h | h⟩ := hK.exists_minimalCrossingPath hFK hFconn hFloc
  · rcases key hK h with ⟨w, hw, hmaj⟩ | ⟨v, R, hR, hban⟩ | hstar
    exacts [Or.inl ⟨w, hfF w hw, hmaj⟩,
      Or.inr (Or.inl ⟨f₁, v, R, fun w hw => hfF w (hR w hw), hban⟩),
      Or.inr (Or.inr ⟨f₁, fk, f, hfF, Or.inl hstar⟩)]
  · rcases key (maximalStaircase_swap.mp hK) h with ⟨w, hw, hmaj⟩ | ⟨v, R, hR, hban, hno⟩ | hstar
    · exact Or.inl ⟨w, hfF w hw, majorForStaircase_swap.mpr hmaj⟩
    · exact Or.inr (Or.inl ⟨v, f₁, R.reverse, fun w hw => hfF w (hR w (List.mem_reverse.mp hw)),
        hban.swap, fun w hw r hr => hno w (List.mem_reverse.mp hw) r (List.mem_reverse.mpr hr)⟩)
    · refine Or.inr (Or.inr ⟨f₁, fk, f, hfF, Or.inr ⟨hstar.isPathFrom, hstar.isLeftStar, ?_,
        hstar.anticomplete⟩⟩)
      simpa only [List.mem_reverse] using hstar.exists_adj_banister

/-! ### Examples -/

/-- In the path `0-1-2-3-4`, let `A = {0}`, `B = {4}` and `C = ∅`. The left-star `1` sees the vertex
`2` of the list `[3, 2]`. -/
example : IsStarPath (SimpleGraph.pathGraph 5) {0} ∅ {4} 3 [3, 2] 1 [1] 1 := by
  refine ⟨isPathFrom_singleton _ 1, ⟨by decide, by unfold VertexComplete; decide,
    by unfold VertexAnticomplete; decide⟩, by decide, ?_⟩
  unfold SimpleGraph.IsAntiCompleteBetween
  decide

end PaperLib.PerfectGraph
