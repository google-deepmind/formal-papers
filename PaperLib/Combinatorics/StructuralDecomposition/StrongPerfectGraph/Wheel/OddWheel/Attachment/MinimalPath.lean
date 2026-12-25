/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.Transition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.RimArm
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SharedNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SplitPath

/-!
# A shortest path with mixed attachments

Let `(C, Y)` be a wheel in a graph of the class `F₆`. A set of rim vertices is mixed if it contains
two vertices of opposite wheel parity and two nonadjacent vertices. Let `R` be a path off the rim
with at least one edge and no `Y`-complete vertex. Suppose the attachments of `R` contain two
nonadjacent vertices of opposite wheel parity. This file shows that the attachments of `R` without
its last vertex or those of `R` without its first vertex are mixed.

Suppose neither set is mixed. If one of them has vertices of both wheel parities, then it consists
of the two ends of a rim edge. The other set contains at most one of these ends, and both cases are
impossible. So each set has only one wheel parity. Then only the ends of `R` have rim neighbours,
and all rim neighbours of one end are adjacent to all rim neighbours of the other end.

## Main definitions

* `IsMixed`: a set of rim vertices with an opposite pair and a nonadjacent pair

## Main results

* `WheelPath.isMixed_or_isMixed`: one end of the path can be removed

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {R : List V}
  {f g x y z a c d r : V} {X : Set V}

/-- The set `X` contains two vertices of different colours and two distinct nonadjacent vertices. -/
structure IsMixed (G : SimpleGraph V) (π : V → ℕ) (X : Set V) : Prop where
  /-- Two vertices of `X` have different colours. -/
  exists_ne : ∃ a ∈ X, ∃ b ∈ X, π a ≠ π b
  /-- Two distinct vertices of `X` are not adjacent. -/
  exists_not_adj : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ G.Adj a b

/-- Colour the path `0-1-2-3` with `0, 0, 1, 1`. Then the set `{0, 2}` is mixed. -/
example : IsMixed (SimpleGraph.pathGraph 4) (fun v => v.val / 2) {0, 2} where
  exists_ne := ⟨0, by simp, 2, by simp, by decide⟩
  exists_not_adj := ⟨0, by simp, 2, by simp, by decide, by simp [SimpleGraph.pathGraph_adj]⟩

/-- The rim neighbours of the vertices of `R` other than `v`. -/
private abbrev rest (G : SimpleGraph V) (C R : List V) (v : V) : Set V :=
  attachments G ({x | x ∈ R} \ {v}) {u | u ∈ C}

/-- A rim neighbour of a vertex of `R` other than `v` is in `rest G C R v`. -/
private theorem mem_rest {v : V} (hr : r ∈ R) (hrv : r ≠ v) (hc : c ∈ C) (hrc : G.Adj r c) :
    c ∈ rest G C R v := ⟨hc, r, ⟨hr, hrv⟩, hrc.symm⟩

/-- A vertex that is adjacent to `R` is adjacent to `v` if it has no neighbour on `R` other than
`v`. -/
private theorem adj_of_notMem_rest {v w : V} (hc : c ∈ rest G C R w) (hc' : c ∉ rest G C R v) :
    G.Adj v c := by
  obtain ⟨hcC, r, ⟨hr, -⟩, hcr⟩ := hc
  by_contra hvc
  exact hc' (mem_rest hr (fun he => hvc (he ▸ hcr.symm)) hcC hcr.symm)

/-- Suppose the rim neighbours of `R` without `v` are not mixed and contain vertices `z` and `a` of
different colours. Then `za` is an edge, and there are no others. Otherwise the rim has a
triangle. -/
private theorem adj_and_eq_or_eq {v : V} (hC : IsHoleList G C) (hX : ¬ IsMixed G π (rest G C R v))
    (hz : z ∈ rest G C R v) (ha : a ∈ rest G C R v) (hπ : π z ≠ π a) :
    G.Adj z a ∧ ∀ c ∈ rest G C R v, c = z ∨ c = a := by
  have hadj : ∀ {x y : V}, x ∈ rest G C R v → y ∈ rest G C R v → x ≠ y → G.Adj x y :=
    fun hx hy hxy => by_contra fun hadj => hX ⟨⟨z, hz, a, ha, hπ⟩, _, hx, _, hy, hxy, hadj⟩
  have hza := hadj hz ha (ne_of_apply_ne π hπ)
  refine ⟨hza, fun c hc => ?_⟩
  by_contra! hne
  exact hC.no_triangle hc.1 hz.1 ha.1 (hadj hc hz hne.1) hza (hadj hc ha hne.2)

/-- This structure collects the hypotheses of the proof by contradiction in this file. The rim
neighbours of `R` without `g` are not mixed, and neither are the rim neighbours of `R` without `f`.
The vertex `x` is in the first set, the vertex `y` is in the second one, and `x` and `y` are not
adjacent and have different colours. -/
private structure Unmixed (G : SimpleGraph V) (C : List V) (Y : Set V) (π : V → ℕ) (R : List V)
    (f g x y : V) : Prop extends WheelPath G C Y π R f g where
  not_isMixed_left : ¬ IsMixed G π (rest G C R g)
  not_isMixed_right : ¬ IsMixed G π (rest G C R f)
  mem_left : x ∈ rest G C R g
  mem_right : y ∈ rest G C R f
  colour_ne : π x ≠ π y
  not_adj : ¬ G.Adj x y

namespace Unmixed

/-- The path can be read in the other direction. -/
private theorem symm (h : Unmixed G C Y π R f g x y) : Unmixed G C Y π R.reverse g f y x := by
  have hrev : ∀ v, rest G C R.reverse v = rest G C R v := fun v => by
    simp only [rest, List.mem_reverse]
  exact ⟨h.toWheelPath.reverse, hrev f ▸ h.not_isMixed_right, hrev g ▸ h.not_isMixed_left,
    hrev f ▸ h.mem_right, hrev g ▸ h.mem_left, h.colour_ne.symm, fun hyx => h.not_adj hyx.symm⟩

/-- The case where the rim neighbours of `R` without `g` are the ends `z` and `a` of an edge with
ends of different colours, and `a` also has a neighbour on `R` other than `f`. -/
private theorem false_of_mem_inter [Finite V] (h : Unmixed G C Y π R f g x y)
    (hz : z ∈ rest G C R g) (ha : a ∈ rest G C R g) (hπ : π z ≠ π a)
    (ha' : a ∈ rest G C R f) : False := by
  have hC := h.isHoleList
  have hxy := h.colour_ne
  obtain ⟨hza, hX₁⟩ := adj_and_eq_or_eq hC h.not_isMixed_left hz ha hπ
  have hz' : z ∉ rest G C R f := fun hz' => by
    have hX₂ := (adj_and_eq_or_eq hC h.not_isMixed_right hz' ha' hπ).2
    rcases hX₁ x h.mem_left with rfl | rfl <;> rcases hX₂ y h.mem_right with rfl | rfl
    exacts [hxy rfl, h.not_adj hza, h.not_adj hza.symm, hxy rfl]
  -- the rim neighbours of `R` without `f` have the colour of `a`
  have hX₂ : ∀ c ∈ rest G C R f, π c ≠ π z := fun c hc hcz => by
    obtain ⟨hca, hX₂⟩ := adj_and_eq_or_eq hC h.not_isMixed_right hc ha' (hcz ▸ hπ)
    rcases hX₁ x h.mem_left with rfl | rfl <;> rcases hX₂ y h.mem_right with rfl | rfl
    exacts [hxy hcz.symm, h.not_adj hza, h.not_adj hca.symm, hxy rfl]
  obtain rfl : x = z := (hX₁ x h.mem_left).resolve_right fun he =>
    hxy (h.isParityColouring.eq_of_ne (he ▸ hπ.symm) (hX₂ y h.mem_right))
  have hgy : G.Adj g y := adj_of_notMem_rest h.mem_right fun hy' =>
    (hX₁ y hy').elim (fun he => hxy (he ▸ rfl)) fun he => h.not_adj (he ▸ hza)
  refine h.false_of_shared_neighbour hz.1 ha.1 hza hπ
    (fun r hr => ⟨fun hrz => ?_, fun he => he ▸ adj_of_notMem_rest hz hz'⟩)
    (fun r hr hrg c hc hrc => hX₁ c (mem_rest hr hrg hc hrc))
    (have ⟨r, hr, har⟩ := ha'.2; ⟨r, hr.1, hr.2, har⟩)
    (fun c hc hgc => hX₂ c (mem_rest h.isPathFrom.ends_mem.2 h.ne.symm hc hgc))
    ⟨y, h.mem_right.1, hgy, h.not_adj⟩
  by_contra hrf
  exact hz' (mem_rest hr hrf hz.1 hrz)

/-- All rim neighbours of `R` without `g` have the same colour. -/
private theorem colour_eq [Finite V] (h : Unmixed G C Y π R f g x y) (hz : z ∈ rest G C R g)
    (ha : a ∈ rest G C R g) : π z = π a := by
  by_contra hπ
  have ha' : a ∉ rest G C R f := h.false_of_mem_inter hz ha hπ
  have hz' : z ∉ rest G C R f := h.false_of_mem_inter ha hz (Ne.symm hπ)
  obtain ⟨hza, hX₁⟩ := adj_and_eq_or_eq h.isHoleList h.not_isMixed_left hz ha hπ
  have hX₂ : ∀ c ∈ rest G C R f, c ≠ z ∧ c ≠ a := fun c hc =>
    ⟨fun he => hz' (he ▸ hc), fun he => ha' (he ▸ hc)⟩
  refine h.false_of_adj_pair hz.1 ha.1 hza (adj_of_notMem_rest hz hz') (adj_of_notMem_rest ha ha')
    (fun r hr c hc hrc => ?_) ⟨y, h.mem_right.1, adj_of_notMem_rest h.mem_right fun hy' =>
      (hX₁ y hy').elim (hX₂ y h.mem_right).1 (hX₂ y h.mem_right).2⟩
  by_cases hrg : r = g
  · exact Or.inr ⟨hrg, hX₂ c (mem_rest hr (hrg ▸ h.ne.symm) hc hrc)⟩
  · have hc₁ := hX₁ c (mem_rest hr hrg hc hrc)
    refine Or.inl ⟨by_contra fun hrf => ?_, hc₁⟩
    have := hX₂ c (mem_rest hr hrf hc hrc)
    exact hc₁.elim this.1 this.2

/-- The hypotheses are contradictory: only the ends of `R` have rim neighbours, and those of `f`
have the colour of `x`, while those of `g` have the colour of `y`. So `x` and `y` are adjacent. -/
private theorem false [Finite V] (h : Unmixed G C Y π R f g x y) : False := by
  have hX₁ := fun c => h.colour_eq (a := c) h.mem_left
  have hX₂ : ∀ c ∈ rest G C R f, π y = π c := fun c hc =>
    h.symm.colour_eq h.symm.mem_left (by simpa only [rest, List.mem_reverse] using hc)
  obtain ⟨hf, hg⟩ := h.isPathFrom.ends_mem
  have hS : SplitPath G C Y π R f g :=
    { h.toWheelPath with
      eq_or_eq := fun r hr c hc hrc => by
        by_contra! hne
        exact h.colour_ne ((hX₁ c (mem_rest hr hne.2 hc hrc)).trans
          (hX₂ c (mem_rest hr hne.1 hc hrc)).symm)
      colour_ne := fun c hc d hd hfc hgd => by
        rw [← hX₁ c (mem_rest hf h.ne hc hfc), ← hX₂ d (mem_rest hg h.ne.symm hd hgd)]
        exact h.colour_ne }
  exact h.not_adj (hS.adj_of_adj h.mem_left.1 h.mem_right.1
    (adj_of_notMem_rest h.mem_left fun hx => h.colour_ne (hX₂ x hx).symm)
    (adj_of_notMem_rest h.mem_right fun hy => h.colour_ne (hX₁ y hy)))

end Unmixed

/-- Let `R` be a path from `f` to `g` off the rim, and suppose its attachments contain two
nonadjacent vertices `x` and `y` of different colours. Then the attachments of `R` without `g` are
mixed, or the attachments of `R` without `f` are. -/
theorem WheelPath.isMixed_or_isMixed [Finite V] (h : WheelPath G C Y π R f g)
    (hx : x ∈ attachments G {x | x ∈ R} {u | u ∈ C})
    (hy : y ∈ attachments G {x | x ∈ R} {u | u ∈ C}) (hxy : π x ≠ π y) (hadj : ¬ G.Adj x y) :
    IsMixed G π (attachments G ({x | x ∈ R} \ {g}) {u | u ∈ C}) ∨
      IsMixed G π (attachments G ({x | x ∈ R} \ {f}) {u | u ∈ C}) := by
  by_contra! hmix
  have hmem : ∀ c ∈ attachments G {x | x ∈ R} {u | u ∈ C}, c ∈ rest G C R g ∨ c ∈ rest G C R f := by
    rintro c ⟨hc, r, hr, hcr⟩
    by_cases hrg : r = g
    · exact Or.inr (mem_rest hr (hrg ▸ h.ne.symm) hc hcr.symm)
    · exact Or.inl (mem_rest hr hrg hc hcr.symm)
  have hmixed : ∀ {X : Set V}, x ∈ X → y ∈ X → IsMixed G π X := fun hx hy =>
    ⟨⟨x, hx, y, hy, hxy⟩, x, hx, y, hy, ne_of_apply_ne π hxy, hadj⟩
  rcases hmem x hx with hx | hx <;> rcases hmem y hy with hy | hy
  · exact hmix.1 (hmixed hx hy)
  · exact Unmixed.false ⟨h, hmix.1, hmix.2, hx, hy, hxy, hadj⟩
  · exact Unmixed.false ⟨h, hmix.1, hmix.2, hy, hx, hxy.symm, fun hyx => hadj hyx.symm⟩
  · exact hmix.2 (hmixed hx hy)

end PaperLib.PerfectGraph
