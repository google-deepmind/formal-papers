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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StripEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Larger staircases in the complement

Let `(A, ∅, B)` be a step-connected strip with empty middle class. Two suitable vertices `x, y` turn
it into the step-connected strip `(B ∪ {x}, ∅, A ∪ {y})` of the complement. This happens when `x, y`
are adjacent and see nothing in the strip, and also when `x` is a left-star, `y` is a right-star,
and they are not adjacent. If the strip belongs to a strongly maximal staircase, then the complement
has no banister of length at least three for the new strip.

## Main results

* `StepConnected.compl_adjoin_stars`: the strip from two stars
* `IsLeftStar.isBanister_compl`: an antipath between stars is a banister of the complement
* `StronglyMaximalStaircase.false_of_compl_pair`: the contradiction with strong maximality
* `StronglyMaximalStaircase.false_of_banister_pair`: the contradiction for two adjacent interior
  vertices of a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- Let `p ∈ A` and `q ∈ B`, where `A` and `B` are disjoint and both have another vertex. Suppose
that for every other `a ∈ A` some step has the left ends `p` and `a`, and for every other `b ∈ B`
some step has the right ends `q` and `b`. Then the strip `(A, ∅, B)` is step-connected. -/
private theorem stepConnected_of_steps {p q : V} (hAB : Disjoint A B) (hp : p ∈ A) (hq : q ∈ B)
    (hA : ∃ a ∈ A, a ≠ p) (hB : ∃ b ∈ B, b ≠ q)
    (hstepA : ∀ a ∈ A, a ≠ p → ∃ (R₁ : List V) (b₁ : V) (R₂ : List V) (b₂ : V),
      IsStep G A (∅ : Set V) B p R₁ b₁ a R₂ b₂)
    (hstepB : ∀ b ∈ B, b ≠ q → ∃ (a₁ : V) (R₁ : List V) (a₂ : V) (R₂ : List V),
      IsStep G A (∅ : Set V) B a₁ R₁ q a₂ R₂ b) :
    StepConnected G A (∅ : Set V) B := by
  have hstep : ∀ z ∈ A ∪ B ∪ (∅ : Set V),
      ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
        IsStep G A (∅ : Set V) B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (z ∈ R₁ ∨ z ∈ R₂) := by
    rintro z ((hz | hz) | hz)
    · by_cases hzp : z = p
      · obtain ⟨a, ha, hap⟩ := hA
        obtain ⟨R₁, b₁, R₂, b₂, hs⟩ := hstepA a ha hap
        exact ⟨p, R₁, b₁, a, R₂, b₂, hs,
          Or.inl (hzp ▸ hs.rung₁.first_mem)⟩
      · obtain ⟨R₁, b₁, R₂, b₂, hs⟩ := hstepA z hz hzp
        exact ⟨p, R₁, b₁, z, R₂, b₂, hs, Or.inr hs.rung₂.first_mem⟩
    · by_cases hzq : z = q
      · obtain ⟨b, hb, hbq⟩ := hB
        obtain ⟨a₁, R₁, a₂, R₂, hs⟩ := hstepB b hb hbq
        exact ⟨a₁, R₁, q, a₂, R₂, b, hs,
          Or.inl (hzq ▸ hs.rung₁.last_mem)⟩
      · obtain ⟨a₁, R₁, a₂, R₂, hs⟩ := hstepB z hz hzq
        exact ⟨a₁, R₁, q, a₂, R₂, z, hs, Or.inr hs.rung₂.last_mem⟩
    · exact (Set.notMem_empty z hz).elim
  refine ⟨⟨hAB, Set.disjoint_empty _, Set.disjoint_empty _⟩, ⟨p, hp⟩, ⟨q, hq⟩, fun z hz => ?_,
    hstep, fun X Y hXY hXYdisj hX hY => ?_⟩
  · obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h | h⟩ := hstep z hz
    · exact ⟨a₁, R₁, b₁, hs.rung₁, h⟩
    · exact ⟨a₂, R₂, b₂, hs.rung₂, h⟩
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have hne := hXYdisj.ne_of_mem
    rcases hXY with hXY | hXY
    · rcases hXY.symm.subset hp with hpX | hpY
      · obtain ⟨R₁, b₁, R₂, b₂, hs⟩ := hstepA y (hXY.subset (Or.inr hy)) (hne hpX hy).symm
        exact ⟨p, R₁, b₁, y, R₂, b₂, hs, Or.inl hpX, Or.inl hy⟩
      · obtain ⟨R₁, b₁, R₂, b₂, hs⟩ := hstepA x (hXY.subset (Or.inl hx)) (hne hx hpY)
        exact ⟨x, R₂, b₂, p, R₁, b₁, hs.symm, Or.inl hx, Or.inl hpY⟩
    · rcases hXY.symm.subset hq with hqX | hqY
      · obtain ⟨a₁, R₁, a₂, R₂, hs⟩ := hstepB y (hXY.subset (Or.inr hy)) (hne hqX hy).symm
        exact ⟨a₁, R₁, q, a₂, R₂, y, hs, Or.inr hqX, Or.inr hy⟩
      · obtain ⟨a₁, R₁, a₂, R₂, hs⟩ := hstepB x (hXY.subset (Or.inl hx)) (hne hx hqY)
        exact ⟨a₂, R₂, x, a₁, R₁, q, hs.symm, Or.inr hx, Or.inr hqY⟩

variable {x y : V}

/-- Let the middle class be empty, and let `x, y` be adjacent vertices that see no vertex of
`A ∪ B`. Then adding `x` to `B` and `y` to `A` gives a step-connected strip of the complement. For
an edge `ab` with `a ∈ A` and `b ∈ B`, the edges `xa` and `by` of the complement form a step. -/
private theorem stepConnected_compl_adjoin_pair (hS : StepConnected G A (∅ : Set V) B)
    (hxy : G.Adj x y) (hx : VertexAnticomplete G x (A ∪ B)) (hy : VertexAnticomplete G y (A ∪ B)) :
    StepConnected Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) := by
  have hxout : x ∉ A ∪ B := fun h => hy x h hxy.symm
  have hyout : y ∉ A ∪ B := fun h => hx y h hxy
  have hdisj : Disjoint (B ∪ {x}) (A ∪ {y}) := by
    have hd := hS.disjoint_left_right
    have hne := hxy.ne
    rw [Set.disjoint_left] at hd ⊢
    grind
  have hxc : ∀ z ∈ A ∪ B, Gᶜ.Adj x z := fun z hz =>
    (G.compl_adj x z).mpr ⟨fun he => hxout (he ▸ hz), hx z hz⟩
  have hyc : ∀ z ∈ A ∪ B, Gᶜ.Adj y z := fun z hz =>
    (G.compl_adj y z).mpr ⟨fun he => hyout (he ▸ hz), hy z hz⟩
  have hstep : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b →
      IsStep Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) x [x, a] a b [b, y] y := fun a ha b hb hab =>
    isStep_of_edges hdisj (Or.inr rfl) (Or.inl ha) (Or.inl hb) (Or.inr rfl) (hxc a (Or.inl ha))
      (hyc b (Or.inr hb)).symm (hxc b (Or.inr hb)) (hyc a (Or.inl ha)).symm
      (fun h => ((G.compl_adj x y).mp h).2 hxy) (fun h => ((G.compl_adj a b).mp h).2 hab)
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  refine stepConnected_of_steps (p := x) (q := y) hdisj (Or.inr rfl) (Or.inr rfl)
    ⟨b, Or.inl hb, fun he => hxout (Or.inr (he ▸ hb))⟩
    ⟨a, Or.inl ha, fun he => hyout (Or.inl (he ▸ ha))⟩ (fun c hc hcx => ?_) fun c hc hcy => ?_
  · have hcB : c ∈ B := hc.resolve_right hcx
    obtain ⟨d, hd, hcd⟩ := hS.swap.exists_adj_right_of_empty_middle hcB
    exact ⟨[x, d], d, [c, y], y, hstep d hd c hcB hcd.symm⟩
  · have hcA : c ∈ A := hc.resolve_right hcy
    obtain ⟨d, hd, hcd⟩ := hS.exists_adj_right_of_empty_middle hcA
    exact ⟨d, [d, y], x, [x, c], (hstep c hcA d hd hcd).symm⟩

/-- Let the middle class be empty, and let `x` be a left-star and `y` a right-star that are not
adjacent. Then adding `x` to `B` and `y` to `A` gives a step-connected strip of the complement. For
nonadjacent `a ∈ A` and `b ∈ B`, the edges `xy` and `ba` of the complement form a step. -/
theorem StepConnected.compl_adjoin_stars (hS : StepConnected G A (∅ : Set V) B)
    (hx : IsLeftStar G A (∅ : Set V) B x) (hy : IsRightStar G A (∅ : Set V) B y)
    (hxy : ¬ G.Adj x y) : StepConnected Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) := by
  have hxout : x ∉ A ∪ B := fun h => hx.notMem (Or.inl h)
  have hyout : y ∉ A ∪ B := fun h => hy.notMem (Or.inl h)
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  have hne : x ≠ y := fun he => hy.anticomplete a (Or.inl ha) (he ▸ hx.complete a ha)
  have hdisj : Disjoint (B ∪ {x}) (A ∪ {y}) := by
    have hd := hS.disjoint_left_right
    rw [Set.disjoint_left] at hd ⊢
    grind
  have hstep : ∀ c ∈ A, ∀ d ∈ B, ¬ G.Adj c d →
      IsStep Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) x [x, y] y d [d, c] c := fun c hc d hd hcd =>
    isStep_of_edges hdisj (Or.inr rfl) (Or.inr rfl) (Or.inl hd) (Or.inl hc)
      ((G.compl_adj x y).mpr ⟨hne, hxy⟩)
      ((G.compl_adj d c).mpr
        ⟨(hS.disjoint_left_right.ne_of_mem hc hd).symm, fun h => hcd h.symm⟩)
      ((G.compl_adj x d).mpr ⟨fun he => hxout (Or.inr (he ▸ hd)), hx.anticomplete d (Or.inl hd)⟩)
      ((G.compl_adj y c).mpr ⟨fun he => hyout (Or.inl (he ▸ hc)), hy.anticomplete c (Or.inl hc)⟩)
      (fun h => ((G.compl_adj x c).mp h).2 (hx.complete c hc))
      (fun h => ((G.compl_adj y d).mp h).2 (hy.complete d hd))
  refine stepConnected_of_steps (p := x) (q := y) hdisj (Or.inr rfl) (Or.inr rfl)
    ⟨b, Or.inl hb, fun he => hxout (Or.inr (he ▸ hb))⟩
    ⟨a, Or.inl ha, fun he => hyout (Or.inl (he ▸ ha))⟩ (fun c hc hcx => ?_) fun c hc hcy => ?_
  · have hcB : c ∈ B := hc.resolve_right hcx
    obtain ⟨d, hd, hcd⟩ := hS.swap.exists_not_adj_right hcB
    exact ⟨[x, y], y, [c, d], d, hstep d hd c hcB fun h => hcd h.symm⟩
  · have hcA : c ∈ A := hc.resolve_right hcy
    obtain ⟨d, hd, hcd⟩ := hS.exists_not_adj_right hcA
    exact ⟨x, [x, y], d, [d, c], hstep c hcA d hd hcd⟩

/-- In the complement, a left-star of `(A, ∅, B)` is a left-star of `(B, ∅, A)`. -/
private theorem IsLeftStar.compl (h : IsLeftStar G A (∅ : Set V) B x) :
    IsLeftStar Gᶜ B (∅ : Set V) A x :=
  ⟨Set.union_comm A B ▸ h.notMem,
    fun b hb => ⟨fun he => h.notMem (he ▸ Or.inl (Or.inr hb)), h.anticomplete b (Or.inl hb)⟩,
    fun a ha hxa => hxa.2 (h.complete a (ha.resolve_right (Set.notMem_empty a)))⟩

variable {a₀ b₀ r s : V} {R₀ T : List V}

/-- Let `T` be an antipath from a left-star `r` to a right-star `s` of the strip `(A, ∅, B)`, and
let its interior be complete to `A ∪ B`. In the complement `T` is a banister of the strip
`(B, ∅, A)`. -/
theorem IsLeftStar.isBanister_compl (hr : IsLeftStar G A (∅ : Set V) B r)
    (hs : IsRightStar G A (∅ : Set V) B s) (hT : IsAntipathFrom G T r s)
    (hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B)) :
    IsBanister Gᶜ B (∅ : Set V) A r T s := by
  have hs' := isRightStar_swap.mpr (isRightStar_swap.mp hs).compl
  have hmem : ∀ z ∈ B ∪ A ∪ (∅ : Set V), z ∈ A ∪ B := fun z hz =>
    (hz.resolve_right (Set.notMem_empty z)).symm
  refine ⟨hT, fun z hz hzS => ?_, hr.compl, hs', fun z hz w hw h => h.2 (hTint z hz w (hmem w hw))⟩
  rcases hT.eq_or_eq_or_mem_interior hz with rfl | rfl | hz
  exacts [hr.compl.notMem hzS, hs'.notMem hzS, G.irrefl (hTint z hz z (hmem z hzS))]

/-- Let the staircase be strongly maximal with empty middle class, let `r` be a left-star, `s` a
right-star, and `T` an antipath from `r` to `s` of length at least three whose interior is complete
to `A ∪ B`. Then there are no vertices `x, y` off `T`, with `x ∉ B`, such that `(B ∪ {x}, ∅, A ∪
{y})` is a step-connected strip of the complement, `x` misses only `r` on `T`, and `y` misses only
`s` on `T`. Otherwise `T` is a banister for the new strip in the complement. -/
theorem StronglyMaximalStaircase.false_of_compl_pair
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    (hS : StepConnected Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}))
    (hr : IsLeftStar G A (∅ : Set V) B r) (hs : IsRightStar G A (∅ : Set V) B s)
    (hT : IsAntipathFrom G T r s) (hT3 : 3 ≤ pathLength T)
    (hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B))
    (hxB : x ∉ B) (hx : SeesOnly Gᶜ T r x) (hy : SeesOnly Gᶜ T s y) : False := by
  have hban := (hr.isBanister_compl hs hT hTint).adjoin_pair (hT.ends_ne (by omega))
    hS.toDisjointStrip hx hy
  refine hK.nonempty_or_not_ssubset.resolve_left Set.not_nonempty_empty ⟨hS, hban, hT3⟩
    ((Set.ssubset_iff_of_subset ?_).mpr ⟨x, Or.inl (Or.inl (Or.inr rfl)), ?_⟩)
  · grind
  · rintro ((hxA | hxB') | hx0)
    · exact Set.disjoint_left.mp hS.disjoint_left_right (Or.inr rfl) (Or.inl hxA)
    · exact hxB hxB'
    · exact Set.notMem_empty x hx0

/-- Let the staircase be strongly maximal with empty middle class, and let `T` be an antipath of
length at least three from a left-star `r` to a right-star `s` whose interior is complete to
`A ∪ B`. Then no banister has adjacent interior vertices `x` and `y` such that `x` misses only `r`
on `T` and `y` misses only `s` on `T`. -/
theorem StronglyMaximalStaircase.false_of_banister_pair {a b : V} {R : List V}
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    (hr : IsLeftStar G A (∅ : Set V) B r) (hs : IsRightStar G A (∅ : Set V) B s)
    (hT : IsAntipathFrom G T r s) (hT3 : 3 ≤ pathLength T)
    (hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B))
    (hR : IsBanister G A (∅ : Set V) B a R b) (hxR : x ∈ interior R) (hyR : y ∈ interior R)
    (hxy : G.Adj x y) (hx : ∀ z ∈ T, (Gᶜ.Adj x z ↔ z = r)) (hy : ∀ z ∈ T, (Gᶜ.Adj y z ↔ z = s)) :
    False := by
  have hS := hK.stepConnected
  have hout : ∀ v ∈ interior R, v ∉ A ∪ B := fun v hv h =>
    hR.notMem v (interior_subset hv) (Or.inl h)
  have hanti : ∀ v ∈ interior R, VertexAnticomplete G v (A ∪ B) := fun v hv z hz =>
    hR.interior_anticomplete hv (Or.inl hz)
  -- every vertex of `T` has a neighbour in the strip
  have hoff : ∀ v ∈ interior R, v ∉ T := fun v hv hvT => by
    obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
    obtain ⟨b₁, hb₁⟩ := hS.right_nonempty
    rcases hT.eq_or_eq_or_mem_interior hvT with rfl | rfl | h
    exacts [hanti v hv a₁ (Or.inl ha₁) (hr.complete a₁ ha₁),
      hanti v hv b₁ (Or.inr hb₁) (hs.complete b₁ hb₁),
      hanti v hv a₁ (Or.inl ha₁) (hTint v h a₁ (Or.inl ha₁))]
  exact hK.false_of_compl_pair (stepConnected_compl_adjoin_pair hS hxy
    (hanti x hxR) (hanti y hyR)) hr hs hT hT3 hTint (fun h => hout x hxR (Or.inr h))
    ⟨hoff x hxR, hx⟩ ⟨hoff y hyR, hy⟩

end PaperLib.PerfectGraph
