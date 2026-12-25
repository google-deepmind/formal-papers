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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Enlarging a strip

Add some vertices to the strip of a maximal staircase. If the larger strip with some banister is
again a staircase, then this contradicts maximality. This file gives conditions under which this
happens. A step-connected strip stays step-connected if the new vertices lie on a new step that has
an old end on each side. A banister stays a banister if the new vertices have only the allowed edges
to it.

## Main definitions

* `IsLargerStrip`: a strip that contains another strip

## Main results

* `IsBanister.adjoin_pair`: a banister stays a banister when its strip gets two more vertices
* `MaximalStaircase.false_of_adjoin_step`: the contradiction from a new step
* `MaximalStaircase.false_of_new_rung`: the contradiction from a path that is a new rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B A' C' B' : Set V}

/-! ### Rungs and steps of a larger strip -/

/-- The strip `(A', C', B')` of pairwise disjoint sets contains the strip `(A, C, B)`. -/
structure IsLargerStrip (A C B A' C' B' : Set V) : Prop extends DisjointStrip A' C' B' where
  /-- The set `A'` contains `A`. -/
  left_subset : A ⊆ A'
  /-- The set `C'` contains `C`. -/
  middle_subset : C ⊆ C'
  /-- The set `B'` contains `B`. -/
  right_subset : B ⊆ B'

/-- A vertex of the smaller strip lies in `A` exactly when it lies in `A'`. -/
private theorem IsLargerStrip.mem_left_iff (h : IsLargerStrip A C B A' C' B') {x : V}
    (hx : x ∈ A ∪ B ∪ C) : x ∈ A ↔ x ∈ A' := by
  obtain ⟨hdisj, hA, hC, hB⟩ := h
  simp only [disjointStrip_iff, Set.disjoint_left] at hdisj
  grind

/-- A vertex of the smaller strip lies in `B` exactly when it lies in `B'`. -/
private theorem IsLargerStrip.mem_right_iff (h : IsLargerStrip A C B A' C' B') {x : V}
    (hx : x ∈ A ∪ B ∪ C) : x ∈ B ↔ x ∈ B' := by
  obtain ⟨hdisj, hA, hC, hB⟩ := h
  simp only [disjointStrip_iff, Set.disjoint_left] at hdisj
  grind

/-- A rung of a strip is a rung of every larger strip. -/
private theorem IsRungOfStrip.mono {a b : V} {R : List V} (h : IsRungOfStrip G A C B a R b)
    (hS : IsLargerStrip A C B A' C' B') : IsRungOfStrip G A' C' B' a R b :=
  ⟨h.isPathFrom, hS.left_subset h.left_mem, hS.right_subset h.right_mem,
    fun w hw hwA => h.eq_left w hw ((hS.mem_left_iff (h.mem_strip w hw)).mpr hwA),
    fun w hw hwB => h.eq_right w hw ((hS.mem_right_iff (h.mem_strip w hw)).mpr hwB),
    fun w hw => hS.middle_subset (h.interior_mem w hw)⟩

/-- A step of a strip is a step of every larger strip. -/
private theorem IsStep.mono {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hS : IsLargerStrip A C B A' C' B') :
    IsStep G A' C' B' a₁ R₁ b₁ a₂ R₂ b₂ :=
  ⟨h.rung₁.mono hS, h.rung₂.mono hS, h.disjoint, h.adj_iff⟩

/-! ### Step-connectedness -/

/-- Let `S'` consist of `S` and possibly the vertices `e₁, e₂`, at least one of which lies in `S`.
For every partition of `S'` into nonempty sets `X, Y`, either both sets meet `S`, or the partition
separates `e₁` from `e₂`. -/
private theorem partition_meets_or_separates {S S' X Y : Set V} {e₁ e₂ : V} (hS : S ⊆ S')
    (hS' : ∀ z ∈ S', z ∈ S ∨ z = e₁ ∨ z = e₂) (he : e₁ ∈ S ∨ e₂ ∈ S) (hXY : X ∪ Y = S')
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ((X ∩ S) ∪ (Y ∩ S) = S ∧ (X ∩ S).Nonempty ∧ (Y ∩ S).Nonempty) ∨
      (e₁ ∈ X ∧ e₂ ∈ Y) ∨ (e₂ ∈ X ∧ e₁ ∈ Y) := by
  by_cases h : (X ∩ S).Nonempty ∧ (Y ∩ S).Nonempty
  · refine Or.inl ⟨?_, h⟩
    rw [← Set.union_inter_distrib_right, hXY]
    exact Set.inter_eq_right.mpr hS
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have hmem : ∀ z ∈ S, z ∈ X ∨ z ∈ Y := fun z hz => hXY.symm.subset (hS hz)
    have hx' := hS' x (hXY.subset (Or.inl hx))
    have hy' := hS' y (hXY.subset (Or.inr hy))
    have h : (∀ z ∈ X, z ∉ S) ∨ ∀ z ∈ Y, z ∉ S := by simpa [Set.Nonempty, imp_iff_not_or] using h
    have h₁ := hmem e₁
    have h₂ := hmem e₂
    clear hXY hS hS' hmem
    grind

/-- Let `(A, C, B)` be step-connected, and let `(A', C', B')` be a larger strip of pairwise disjoint
sets. Suppose that every new vertex lies on a step `a₁-R₁-b₁, a₂-R₂-b₂` of the larger strip, that
`a₁` or `a₂` lies in `A`, and that `b₁` or `b₂` lies in `B`. Then `(A', C', B')` is step-connected.
-/
private theorem StepConnected.adjoin_step (hS : StepConnected G A C B)
    (hL : IsLargerStrip A C B A' C' B') {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A' C' B' a₁ R₁ b₁ a₂ R₂ b₂)
    (hcover : ∀ z ∈ A' ∪ B' ∪ C', z ∈ A ∪ B ∪ C ∨ z ∈ R₁ ∨ z ∈ R₂)
    (ha : a₁ ∈ A ∨ a₂ ∈ A) (hb : b₁ ∈ B ∨ b₂ ∈ B) : StepConnected G A' C' B' := by
  refine ⟨hL.toDisjointStrip, hS.left_nonempty.mono hL.left_subset,
    hS.right_nonempty.mono hL.right_subset, fun z hz => ?_, fun z hz => ?_,
    fun X Y hXY hXYdisj hX hY => ?_⟩
  · rcases hcover z hz with hz | hz | hz
    · obtain ⟨a, p, b, hp, hzp⟩ := hS.exists_rung z hz
      exact ⟨a, p, b, hp.mono hL, hzp⟩
    · exact ⟨a₁, R₁, b₁, hstep.rung₁, hz⟩
    · exact ⟨a₂, R₂, b₂, hstep.rung₂, hz⟩
  · rcases hcover z hz with hz | hz
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hzs⟩ := hS.exists_step z hz
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs.mono hL, hzs⟩
    · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hz⟩
  · have hAcover : ∀ z ∈ A', z ∈ A ∨ z = a₁ ∨ z = a₂ := fun z hz =>
      (hcover z (Or.inl (Or.inl hz))).imp (fun h => (hL.mem_left_iff h).mpr hz)
        (Or.imp (fun h => hstep.rung₁.eq_left z h hz) (fun h => hstep.rung₂.eq_left z h hz))
    have hBcover : ∀ z ∈ B', z ∈ B ∨ z = b₁ ∨ z = b₂ := fun z hz =>
      (hcover z (Or.inl (Or.inr hz))).imp (fun h => (hL.mem_right_iff h).mpr hz)
        (Or.imp (fun h => hstep.rung₁.eq_right z h hz) (fun h => hstep.rung₂.eq_right z h hz))
    have hold : ∀ S : Set V, S = A ∨ S = B → (X ∩ S) ∪ (Y ∩ S) = S → (X ∩ S).Nonempty →
        (Y ∩ S).Nonempty →
        ∃ (c₁ : V) (P₁ : List V) (d₁ : V) (c₂ : V) (P₂ : List V) (d₂ : V),
          IsStep G A' C' B' c₁ P₁ d₁ c₂ P₂ d₂ ∧ (c₁ ∈ X ∨ d₁ ∈ X) ∧ (c₂ ∈ Y ∨ d₂ ∈ Y) := by
      intro S hS' hXYS hXS hYS
      obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, h₁, h₂⟩ := hS.exists_step_of_partition (X ∩ S) (Y ∩ S)
        (hS'.imp hXYS.trans hXYS.trans)
        (hXYdisj.mono Set.inter_subset_left Set.inter_subset_left) hXS hYS
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs.mono hL, h₁.imp And.left And.left,
        h₂.imp And.left And.left⟩
    rcases hXY with hXY | hXY
    · rcases partition_meets_or_separates hL.left_subset hAcover ha hXY hX hY with
        ⟨h, hXA, hYA⟩ | h | h
      · exact hold A (Or.inl rfl) h hXA hYA
      · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, Or.inl h.1, Or.inl h.2⟩
      · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, hstep.symm, Or.inl h.1, Or.inl h.2⟩
    · rcases partition_meets_or_separates hL.right_subset hBcover hb hXY hX hY with
        ⟨h, hXB, hYB⟩ | h | h
      · exact hold B (Or.inr rfl) h hXB hYB
      · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, Or.inr h.1, Or.inr h.2⟩
      · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, hstep.symm, Or.inr h.1, Or.inr h.2⟩

/-! ### Banisters of a larger strip -/

variable {a₀ b₀ : V} {R₀ : List V}

/-- A banister `r-R-s` of a strip is a banister of a larger strip if every new vertex lies off `R`
and the only edges from the new vertices to `R` go from `A'` to `r` and from `B'` to `s`. -/
private theorem IsBanister.enlarge {r s : V} {R : List V} (h : IsBanister G A C B r R s)
    (hne : r ≠ s) (hS : IsLargerStrip A C B A' C' B')
    (hnew : ∀ x ∈ A' ∪ B' ∪ C', x ∉ A ∪ B ∪ C →
      x ∉ R ∧ ∀ v ∈ R, (G.Adj x v ↔ (x ∈ A' ∧ v = r) ∨ (x ∈ B' ∧ v = s))) :
    IsBanister G A' C' B' r R s := by
  refine h.isPathFrom.isBanister_of_adj_iff hne hS.toDisjointStrip (fun v hv hx => ?_)
    fun x hx v hv => ?_
  · by_cases hold : v ∈ A ∪ B ∪ C
    · exact h.notMem v hv hold
    · exact (hnew v hx hold).1 hv
  · by_cases hold : x ∈ A ∪ B ∪ C
    · rw [h.adj_iff hold hv, hS.mem_left_iff hold, hS.mem_right_iff hold]
    · exact (hnew x hx hold).2 v hv

/-- Let `r-R-s` be a banister with `r ≠ s`, and let `x, y` be vertices off `R` such that the only
neighbour of `x` on `R` is `r` and the only neighbour of `y` on `R` is `s`. If `A ∪ {x}`, `C` and
`B ∪ {y}` are pairwise disjoint, then `R` stays a banister when `x` is added to `A` and `y` to
`B`. -/
theorem IsBanister.adjoin_pair {r s x y : V} {R : List V} (h : IsBanister G A C B r R s)
    (hne : r ≠ s) (hdisj : DisjointStrip (A ∪ {x}) C (B ∪ {y}))
    (hx : SeesOnly G R r x) (hy : SeesOnly G R s y) :
    IsBanister G (A ∪ {x}) C (B ∪ {y}) r R s := by
  obtain ⟨hxR, hx⟩ := hx
  obtain ⟨hyR, hy⟩ := hy
  have hyA : y ∉ A ∪ {x} := hdisj.disjoint_left_right.notMem_of_mem_right (Or.inr rfl)
  have hxB : x ∉ B ∪ {y} := hdisj.disjoint_left_right.notMem_of_mem_left (Or.inr rfl)
  refine h.enlarge hne ⟨hdisj, Set.subset_union_left, subset_rfl, Set.subset_union_left⟩ ?_
  intro z hz hzold
  grind

/-! ### Contradictions with maximality -/

/-- Let `(A, C, B)` be the strip of a maximal staircase, and let `r-R-s` be a banister of length at
least three. Then there is no larger strip `(A', C', B')` with the following properties. Some step
of `(A', C', B')` covers all new vertices with its two rungs, one of the rungs starts in `A`, and
one of them ends in `B`. The new vertices are off `R`, and their only edges to `R` go from `A'` to
`r` and from `B'` to `s`. Otherwise the larger strip and `R` would form a larger staircase. -/
theorem MaximalStaircase.false_of_adjoin_step (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {r s : V} {R : List V} (hR : IsBanister G A C B r R s) (h3 : 3 ≤ pathLength R)
    (hS : IsLargerStrip A C B A' C' B') {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A' C' B' a₁ R₁ b₁ a₂ R₂ b₂)
    (hcover : ∀ z ∈ A' ∪ B' ∪ C', z ∈ A ∪ B ∪ C ∨ z ∈ R₁ ∨ z ∈ R₂)
    (ha : a₁ ∈ A ∨ a₂ ∈ A) (hb : b₁ ∈ B ∨ b₂ ∈ B)
    (hnew : ∀ x ∈ A' ∪ B' ∪ C', x ∉ A ∪ B ∪ C →
      x ∉ R ∧ ∀ v ∈ R, (G.Adj x v ↔ (x ∈ A' ∧ v = r) ∨ (x ∈ B' ∧ v = s)))
    {x : V} (hx : x ∈ A' ∪ B' ∪ C') (hxold : x ∉ A ∪ B ∪ C) : False :=
  hMax.not_ssubset
    ⟨hMax.stepConnected.adjoin_step hS hstep hcover ha hb,
      hR.enlarge (hR.isPathFrom.ends_ne (by omega)) hS hnew, h3⟩
    hS.left_subset hS.right_subset hS.middle_subset <| (Set.ssubset_iff_of_subset
      (Set.union_subset_union (Set.union_subset_union hS.left_subset hS.right_subset)
        hS.middle_subset)).mpr ⟨x, hx, hxold⟩

/-- Let `a-R-b` be a rung of a maximal staircase, and let `T` be a path from `s` to `t` off `R` with
a vertex outside the strip. Suppose that `s` is the only vertex of the strip on `T` that can be in
`A`, and `t` the only one that can be in `B`. Then it is not possible that the only edges between
`T` and `R` are `sa` and `tb`, and the only edges between the new vertices of `T` and the banister
`a₀-R₀-b₀` are `sa₀` and `tb₀`. Otherwise `T` is a rung of a larger strip. -/
theorem MaximalStaircase.false_of_new_rung (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {a b s t x₀ : V} {R T : List V} (hR : IsRungOfStrip G A C B a R b) (hT : IsPathFrom G T s t)
    (hst : s ≠ t) (hold : ∀ x ∈ T, x ∈ A ∪ B ∪ C → (x ∈ A ↔ x = s) ∧ (x ∈ B ↔ x = t))
    (hx₀T : x₀ ∈ T) (hx₀ : x₀ ∉ A ∪ B ∪ C) (hTR : ∀ x ∈ T, x ∉ R)
    (hcross : JoinedAtEnds G T s t R a b)
    (hcross₀ : ∀ x ∈ T, x ∉ A ∪ B ∪ C →
      x ∉ R₀ ∧ ∀ y ∈ R₀, (G.Adj x y ↔ (x = s ∧ y = a₀) ∨ (x = t ∧ y = b₀))) : False := by
  have hd := hMax.stepConnected.toDisjointStrip
  have hint : ∀ x, x ∈ interior T ↔ x ∈ T ∧ x ≠ s ∧ x ≠ t := fun x =>
    hT.mem_interior_iff
  obtain ⟨hs, ht⟩ := hT.ends_mem
  have hS : IsLargerStrip A C B (A ∪ {s}) (C ∪ {x | x ∈ interior T}) (B ∪ {t}) := by
    refine ⟨?_, Set.subset_union_left, Set.subset_union_left, Set.subset_union_left⟩
    simp only [disjointStrip_iff, Set.disjoint_left] at hd ⊢
    grind
  have hcover : ∀ z ∈ (A ∪ {s}) ∪ (B ∪ {t}) ∪ (C ∪ {x | x ∈ interior T}),
      z ∈ A ∪ B ∪ C ∨ z ∈ T := by
    grind
  refine hMax.false_of_adjoin_step hMax.isBanister hMax.three_le_length hS
    ⟨⟨hT, Or.inr rfl, Or.inr rfl, by grind, by grind, fun _ hz => Or.inr hz⟩, hR.mono hS, hTR,
      hcross⟩
    (fun z hz => (hcover z hz).imp_right Or.inl) (Or.inr hR.left_mem) (Or.inr hR.right_mem) ?_
    (x := x₀) (by grind) hx₀
  intro x hx hxold
  obtain ⟨hxR₀, hadj⟩ := hcross₀ x ((hcover x hx).resolve_left hxold) hxold
  exact ⟨hxR₀, fun v hv => (hadj v hv).trans (by grind)⟩

/-- The strip `({0}, ∅, {1})` stays a strip when `2` is added to its middle set. -/
example : IsLargerStrip {0} ∅ {1} {0} {2} ({1} : Set (Fin 3)) :=
  ⟨⟨by simp, by simp, by simp⟩, subset_rfl, Set.empty_subset _, subset_rfl⟩

end PaperLib.PerfectGraph
