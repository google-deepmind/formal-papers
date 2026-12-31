/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.OutsideComponents
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.ComponentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import Mathlib.Tactic.TypeStar

/-!
# Cubes with both minor and major vertices

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew partition.
Then every component of the minor vertices sees only `A ∪ B` or only `C ∪ D`, and every
anticomponent of the major vertices is complete to `A ∪ B` or to `C ∪ D`. This file finds balanced
skew partitions from this, which gives two contradictions.

First, let the component `F₁` see only `A ∪ B` and let the anticomponent `Y₁` be complete to `A ∪
B`. Then `Y₁`, the other major vertices and `A ∪ B` separate `F₁` from `C ∪ D`. Some `a ∈ A` and `b
∈ B` are nonadjacent, so by statement 14.2 one of them does not see `F₁`. This makes the skew
partition loose. The same argument works for `C ∪ D`.

Second, let all major vertices be complete to `C ∪ D`, let there be at least one, and let no minor
vertex see `C ∪ D`. Take an anticomponent `Y₁` of the major vertices. The vertices of `A` that are
not complete to `Y₁`, and the components that they see, are separated from the vertices of `B` that
are not complete to `Y₁`. No vertex of `D` sees this set, so the skew partition is loose again.

## Main results

* `CubeSetup.not_side_AB`, `CubeSetup.not_side_CD`: the first contradiction
* `CubeSetup.false_of_majors_complete_cd`: the second contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A B C D F₁ Y₁ S : Set V}

/-- Let `F₁` be a component of the minor vertices and `Y₁` an anticomponent of the major vertices.
Let `S` be a proper subset of the cube that is complete to `Y₁`, such that `F₁` sees no vertex of
the cube outside `S`. Then all vertices of `S` in `A ∪ C` are adjacent to all vertices of `S` in `B
∪ D`. -/
private theorem adj_of_mem_side (h : CubeSetup G A B C D) (hF₁ : IsMinorComponent G A B C D F₁)
    (hY₁ : IsMajorAnticomponent G A B C D Y₁) (hS : S ⊆ A ∪ B ∪ C ∪ D)
    (hout : ∃ v ∈ A ∪ B ∪ C ∪ D, v ∉ S) (hSY₁ : G.IsCompleteBetween S Y₁)
    (hSF₁ : ∀ v ∈ A ∪ B ∪ C ∪ D, v ∉ S → VertexAnticomplete G v F₁) {p q : V} (hp : p ∈ A ∪ C)
    (hpS : p ∈ S) (hq : q ∈ B ∪ D) (hqS : q ∈ S) : G.Adj p q := by
  by_contra hpq
  have hloose : ∃ v ∈ S, VertexAnticomplete G v F₁ := by
    by_contra! hsee
    refine hpq (hF₁.adj h.toInF5 h.toMaximalCube hp hq ?_ ?_)
    · simpa [VertexAnticomplete] using hsee p hpS
    · simpa [VertexAnticomplete] using hsee q hqS
  obtain ⟨v, hvK, hvS⟩ := hout
  refine h.not_admitsBalancedSkewPartition (balancedSkewPartition_of_anticomponent h.toInF5
    h.toMaximalCube hY₁ ⟨p, hpS⟩ hSY₁ hF₁.nonempty
    (Set.disjoint_left.mpr fun x hx hxF => (hF₁.minor hxF).notMem (hS hx))
    (fun x hx hxmajor => h.toIsCube.not_minorForCube_of_majorForCube hxmajor (hF₁.minor hx))
    (fun x hx v => hF₁.mem_of_adj hx) (fun x hx v hv hxv => Or.inl ?_)
    ⟨v, hvK, fun h => h.elim hvS fun h => (hF₁.minor h).notMem hvK⟩ (Or.inl hloose))
  by_contra hvS
  exact hSF₁ v hv hvS x hx hxv.symm

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. If a component of the minor vertices sees no vertex of `C ∪ D`, then no anticomponent of
the major vertices is complete to `A ∪ B`. -/
theorem CubeSetup.not_side_AB (h : CubeSetup G A B C D) (hF₁ : IsMinorComponent G A B C D F₁)
    (hF₁CD : G.IsAntiCompleteBetween (C ∪ D) F₁) (hY₁ : IsMajorAnticomponent G A B C D Y₁) :
    ¬ G.IsCompleteBetween (A ∪ B) Y₁ := by
  intro hY₁AB
  have hK := h.toIsCube
  obtain ⟨a, ha⟩ := hK.nonempty_A
  obtain ⟨b, hb, hab⟩ := hK.squareConnected.exists_not_adj ha
  obtain ⟨c, hc⟩ := hK.nonempty_C
  refine hab (adj_of_mem_side h hF₁ hY₁ (S := A ∪ B) (fun x hx => Or.inl (Or.inl hx))
    ⟨c, Or.inl (Or.inr hc), ?_⟩ hY₁AB (fun v hv hvS x hx => hF₁CD ?_ hx) (Or.inl ha) (Or.inl ha)
    (Or.inl hb) (Or.inr hb))
  · exact fun h => h.elim (fun h => Set.disjoint_left.mp hK.disjoint_A_C h hc)
      fun h => Set.disjoint_left.mp hK.disjoint_B_C h hc
  · exact hv.elim (fun hv => Or.inl (hv.resolve_left hvS)) Or.inr

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. If a component of the minor vertices sees no vertex of `A ∪ B`, then no anticomponent of
the major vertices is complete to `C ∪ D`. -/
theorem CubeSetup.not_side_CD (h : CubeSetup G A B C D) (hF₁ : IsMinorComponent G A B C D F₁)
    (hF₁AB : G.IsAntiCompleteBetween (A ∪ B) F₁) (hY₁ : IsMajorAnticomponent G A B C D Y₁) :
    ¬ G.IsCompleteBetween (C ∪ D) Y₁ := by
  intro hY₁CD
  have hK := h.toIsCube
  obtain ⟨c, hc⟩ := hK.nonempty_C
  obtain ⟨d, hd, hcd⟩ := hK.antisquareConnected.exists_not_adj hc
  obtain ⟨a, ha⟩ := hK.nonempty_A
  refine hcd (adj_of_mem_side h hF₁ hY₁ (S := C ∪ D)
    (fun x hx => hx.elim (fun hx => Or.inl (Or.inr hx)) Or.inr) ⟨a, Or.inl (Or.inl (Or.inl ha)), ?_⟩
    hY₁CD (fun v hv hvS x hx => hF₁AB ?_ hx) (Or.inr hc) (Or.inl hc) (Or.inr hd) (Or.inr hd))
  · exact fun h => h.elim (Set.disjoint_left.mp hK.disjoint_A_C ha)
      (Set.disjoint_left.mp hK.disjoint_A_D ha)
  · rcases hv with (hv | hv) | hv
    exacts [hv, (hvS (Or.inl hv)).elim, (hvS (Or.inr hv)).elim]

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. If no minor vertex sees a vertex of `C ∪ D`, then no anticomponent of the major vertices
is complete to `C ∪ D`. -/
theorem CubeSetup.false_of_majors_complete_cd (h : CubeSetup G A B C D)
    (hY₁ : IsMajorAnticomponent G A B C D Y₁) (hYCD : G.IsCompleteBetween (C ∪ D) Y₁)
    (hFCD : ∀ v ∈ C ∪ D, ∀ x, MinorForCube G A B C D x → ¬ G.Adj v x) : False := by
  have hG := h.toInF5
  have hcube := h.toMaximalCube
  have hK := h.toIsCube
  -- `A` and `B` have vertices that are not complete to `Y₁`
  have hA : ∃ a ∈ A, ¬ VertexComplete G a Y₁ := by
    by_contra! hA
    exact hY₁.not_isCompleteBetween_ad h fun v hv y hy =>
      hv.elim (fun hv => hA v hv y hy) fun hv => hYCD (Or.inr hv) hy
  have hB : ∃ b ∈ B, ¬ VertexComplete G b Y₁ := by
    by_contra! hB
    exact (hK.isMajorAnticomponent_swap_iff.mpr hY₁).not_isCompleteBetween_ad h.swap
      fun v hv y hy => hv.elim (fun hv => hB v hv y hy) fun hv => hYCD (Or.inl hv) hy
  obtain ⟨a, ha, haY₁⟩ := hA
  obtain ⟨b, hb, hbY₁⟩ := hB
  obtain ⟨d, hd⟩ := hK.nonempty_D
  have hbK : b ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inr hb))
  -- `L` consists of the vertices of `A` that are not complete to `Y₁` and the components they see
  set L := withMinors G A B C D {a ∈ A | ¬ VertexComplete G a Y₁} with hLdef
  -- a vertex of `B` that is not complete to `Y₁` does not see `L`
  have hLB : ∀ b ∈ B, ¬ VertexComplete G b Y₁ → ∀ x ∈ L, ¬ G.Adj b x := by
    have hAB : ∀ a ∈ A, ¬ VertexComplete G a Y₁ → ∀ b ∈ B, ¬ VertexComplete G b Y₁ →
        ¬ G.Adj a b := fun a ha haY₁ b hb hbY₁ hab =>
      (hY₁.complete_or_complete hG hcube (Or.inl ha) (Or.inl hb) hab).elim haY₁ hbY₁
    rintro b hb hbY₁ x (hx | ⟨F₁, hF₁, hxF₁, a, ha, haF₁⟩) hbx
    · exact hAB x hx.1 hx.2 b hb hbY₁ hbx.symm
    · exact hAB a ha.1 ha.2 b hb hbY₁
        (hF₁.adj hG hcube (Or.inl ha.1) (Or.inl hb) haF₁ ⟨x, hxF₁, hbx⟩)
  have hLcomplete : ∀ x ∈ A ∪ B ∪ C ∪ D, x ∈ L → x ∈ A ∧ ¬ VertexComplete G x Y₁ :=
    fun x hxK hxL => (mem_or_minor_of_mem_withMinors hxL).resolve_right fun hxF => hxF.notMem hxK
  refine h.not_admitsBalancedSkewPartition (balancedSkewPartition_of_anticomponent hG hcube hY₁
    (S := {v ∈ A ∪ B ∪ C ∪ D | VertexComplete G v Y₁}) (L := L)
    ⟨d, Or.inr hd, fun y hy => hYCD (Or.inr hd) hy⟩ (fun v hv y hy => hv.2 y hy)
    ⟨a, Or.inl ⟨ha, haY₁⟩⟩ (Set.disjoint_left.mpr fun x hx hxL => (hLcomplete x hx.1 hxL).2 hx.2)
    (fun x hx hxmajor => ?_) (fun x hx v hv => mem_withMinors_of_adj hx hv)
    (fun x hx v hv hxv => ?_)
    ⟨b, hbK, fun h => h.elim (fun h => hbY₁ h.2) fun h => ?_⟩
    (Or.inl ⟨d, ⟨Or.inr hd, fun y hy => hYCD (Or.inr hd) hy⟩, fun x hx hdx => ?_⟩))
  · rcases mem_or_minor_of_mem_withMinors hx with hxA | hxF
    exacts [hxmajor.notMem (Or.inl (Or.inl (Or.inl hxA.1))),
      hK.not_minorForCube_of_majorForCube hxmajor hxF]
  · by_cases hvY₁ : VertexComplete G v Y₁
    · exact Or.inl ⟨hv, hvY₁⟩
    rcases hv with ((hvA | hvB) | hvC) | hvD
    exacts [Or.inr (Or.inl ⟨hvA, hvY₁⟩), (hLB v hvB hvY₁ x hx hxv.symm).elim,
      (hvY₁ fun y hy => hYCD (Or.inl hvC) hy).elim, (hvY₁ fun y hy => hYCD (Or.inr hvD) hy).elim]
  · exact Set.disjoint_left.mp hK.disjoint_A_B (hLcomplete b hbK h).1 hb
  · rcases mem_or_minor_of_mem_withMinors hx with hxA | hxF
    exacts [hK.anticomplete_A_D hxA.1 hd hdx.symm, hFCD d (Or.inr hd) x hxF hdx]

end PaperLib.PerfectGraph
