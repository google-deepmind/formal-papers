/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Complete edges meet every meeting extra pair

When the antipath `Q` is odd, this file shows that each `Y`-complete edge meets one of any two
meeting edges from `X₁` and `X₂`. Otherwise `Q` could be completed to an odd antihole. Many later
steps of the odd case use this fact.

## Main results

* `complete_edge_meets_extra_pair_of_odd_antipath`: a complete edge meets one of two extra edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A three-vertex induced path. -/
private theorem isPathList_three {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hxzne : x ≠ z) :
    IsPathList G [x, y, z] := by
  have hxy' : x ≠ y := hxy.ne
  have hyz' : y ≠ z := hyz.ne
  refine ⟨by simp, by simp [hxy', hyz', hxzne], ?_⟩
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < [x, y, z].length) (hj : j < [x, y, z].length),
      (G.Adj ([x, y, z][i]'hi) ([x, y, z][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi3 hj3
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
      first
        | exact iff_of_false (fun h => G.irrefl h) (by decide)
        | exact iff_of_true hxy (by decide)
        | exact iff_of_true hyz (by decide)
        | exact iff_of_true hxy.symm (by decide)
        | exact iff_of_true hyz.symm (by decide)
        | exact iff_of_false hxz (by decide)
        | exact iff_of_false (fun h => hxz h.symm) (by decide)
  intro i j hi hj
  exact key i j (by simpa using hi) (by simpa using hj) hi hj

/-- An edge in `extraEdges` for `y` maps to a vertex nonadjacent to `y`. -/
private theorem not_adj_of_mem_extraEdges {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {Y : Set V} {y : V} {e : Sym2 (Fin n)} (he : e ∈ extraEdges G H K φ Y y) :
    ¬ G.Adj (↑(φ ⟨e, he.1.1⟩) : V) y := by
  obtain ⟨⟨heE, hc⟩, hn⟩ := he
  intro hadj
  refine hn ⟨heE, fun x hx => ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ hadj
  · exact hc x ⟨hx, by simpa using hxy⟩

/-- Disjoint edges of `H` map to nonadjacent vertices of `G`. -/
private theorem not_adj_of_disjointEdges {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {e f : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (hdisj : DisjointEdges e f) :
    ¬ G.Adj (↑(φ ⟨e, he⟩) : V) (↑(φ ⟨f, hf⟩) : V) := by
  intro hadj
  obtain ⟨-, w, hw₁, hw₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mp hadj)
  exact hdisj w ⟨hw₁, hw₂⟩

/-- Distinct meeting edges of `H` map to adjacent vertices of `G`. -/
private theorem adj_of_meetEdges {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {e f : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (hne : (↑(φ ⟨e, he⟩) : V) ≠ (↑(φ ⟨f, hf⟩) : V)) (hmeet : MeetEdges e f) :
    G.Adj (↑(φ ⟨e, he⟩) : V) (↑(φ ⟨f, hf⟩) : V) := by
  have hsub : (⟨e, he⟩ : H.edgeSet) ≠ ⟨f, hf⟩ :=
    fun h => hne (congrArg (fun w : H.edgeSet => (↑(φ w) : V)) h)
  have hw : ∃ w : Fin n, w ∈ e ∧ w ∈ f := by
    by_contra hw'
    push Not at hw'
    exact hmeet (fun w hw'' => hw' w hw''.1 hw''.2)
  obtain ⟨w, hw₁, hw₂⟩ := hw
  exact φ.map_adj_iff.mpr (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hsub, w, hw₁, hw₂⟩)

/-- An antipath with distinct endpoints has at least two vertices. -/
private theorem two_le_length_of_isAntipathFrom {G : SimpleGraph V} {Q : List V} {y₁ y₂ : V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hy : y₁ ≠ y₂) : 2 ≤ Q.length := by
  by_contra hcon
  push Not at hcon
  have h1 : Q.length = 1 := by
    rcases Nat.eq_zero_or_pos Q.length with h0 | h0
    · exact absurd (List.eq_nil_of_length_eq_zero h0) hQ.ne_nil
    · omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
  have hy₁Q : y₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
  have hy₂Q : y₂ ∈ Q := List.mem_of_mem_getLast? hQ.getLast?_eq
  rw [ha] at hy₁Q hy₂Q
  exact hy ((List.eq_of_mem_singleton hy₁Q).trans (List.eq_of_mem_singleton hy₂Q).symm)

/-- Complementary edges between `Q` and `[z₂, zf, z₁]` are precisely `y₂-z₂` and `y₁-z₁`. -/
private theorem cross_compl_adj_iff {G : SimpleGraph V} {Y : Set V} {Q : List V}
    {y₁ y₂ z₁ z₂ zf : V} (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hc₁ : ∀ x ∈ Y \ {y₁}, G.Adj z₁ x) (hc₂ : ∀ x ∈ Y \ {y₂}, G.Adj z₂ x)
    (hcf : ∀ x ∈ Y, G.Adj zf x)
    (hnadj₁ : ¬ G.Adj z₁ y₁) (hnadj₂ : ¬ G.Adj z₂ y₂)
    (hz₁ny₁ : z₁ ≠ y₁) (hz₂ny₂ : z₂ ≠ y₂)
    (hz₁z₂ : z₁ ≠ z₂) (hzfz₁ : zf ≠ z₁) (hzfz₂ : zf ≠ z₂) :
    ∀ x ∈ Q, ∀ y ∈ [z₂, zf, z₁],
      (Gᶜ.Adj x y ↔ (x = y₂ ∧ y = z₂) ∨ (x = y₁ ∧ y = z₁)) := by
  intro x hx y hymem
  have hxY : x ∈ Y := (hQY x).mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl
  · by_cases hxy₂ : x = y₂
    · subst hxy₂
      exact iff_of_true ⟨hz₂ny₂.symm, fun h => hnadj₂ h.symm⟩ (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (fun h => h.2 (hc₂ x ⟨hxY, by simpa using hxy₂⟩).symm) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hxy₂ h
      · exact hz₁z₂ h.symm
  · refine iff_of_false (fun h => h.2 (hcf x hxY).symm) ?_
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact hzfz₂ h
    · exact hzfz₁ h
  · by_cases hxy₁ : x = y₁
    · subst hxy₁
      exact iff_of_true ⟨hz₁ny₁.symm, fun h => hnadj₁ h.symm⟩ (Or.inr ⟨rfl, rfl⟩)
    · refine iff_of_false (fun h => h.2 (hc₁ x ⟨hxY, by simpa using hxy₁⟩).symm) ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hz₁z₂ h
      · exact hxy₁ h

/-- If `Q` is odd and `h₁ ∈ X₁` meets `h₂ ∈ X₂`, then every edge in `X` meets at least one of `h₁`
and `h₂`. -/
theorem complete_edge_meets_extra_pair_of_odd_antipath
    (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (h₁ h₂ f : Sym2 (Fin n))
    (hh₁ : h₁ ∈ extraEdges G H K φ Y y₁) (hh₂ : h₂ ∈ extraEdges G H K φ Y y₂)
    (hmeet : MeetEdges h₁ h₂)
    (hf : f ∈ completeEdges G H K φ Y) :
    MeetEdges f h₁ ∨ MeetEdges f h₂ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnm₁, hnm₂⟩ := hcon
  have hdisj₁ : DisjointEdges f h₁ := not_not.mp hnm₁
  have hdisj₂ : DisjointEdges f h₂ := not_not.mp hnm₂
  have he₁ : h₁ ∈ H.edgeSet := hh₁.1.1
  have hc₁ : ∀ x ∈ Y \ {y₁}, G.Adj (↑(φ ⟨h₁, he₁⟩) : V) x := hh₁.1.2
  have he₂ : h₂ ∈ H.edgeSet := hh₂.1.1
  have hc₂ : ∀ x ∈ Y \ {y₂}, G.Adj (↑(φ ⟨h₂, he₂⟩) : V) x := hh₂.1.2
  obtain ⟨hef, hcf⟩ := hf
  set z₁ : V := (↑(φ ⟨h₁, he₁⟩) : V)
  set z₂ : V := (↑(φ ⟨h₂, he₂⟩) : V)
  set zf : V := (↑(φ ⟨f, hef⟩) : V)
  have hnadj₁ : ¬ G.Adj z₁ y₁ := not_adj_of_mem_extraEdges hh₁
  have hnadj₂ : ¬ G.Adj z₂ y₂ := not_adj_of_mem_extraEdges hh₂
  have hy₁Y : y₁ ∈ Y := (hQY y₁).mp (List.mem_of_mem_head? hQ.head?_eq)
  have hy₂Y : y₂ ∈ Y := (hQY y₂).mp (List.mem_of_mem_getLast? hQ.getLast?_eq)
  have hz₁ny₁ : z₁ ≠ y₁ := fun h => (hYmajor y₁ hy₁Y).1 (h ▸ (φ ⟨h₁, he₁⟩).2)
  have hz₂ny₂ : z₂ ≠ y₂ := fun h => (hYmajor y₂ hy₂Y).1 (h ▸ (φ ⟨h₂, he₂⟩).2)
  have hadj₂₁ : G.Adj z₂ y₁ := hc₂ y₁ ⟨hy₁Y, by simpa using hy⟩
  have hz₁Y : z₁ ∉ Y := fun h => G.irrefl (hc₁ z₁ ⟨h, by simpa using hz₁ny₁⟩)
  have hz₂Y : z₂ ∉ Y := fun h => G.irrefl (hc₂ z₂ ⟨h, by simpa using hz₂ny₂⟩)
  have hzfY : zf ∉ Y := fun h => G.irrefl (hcf zf h)
  have hz₁z₂ : z₁ ≠ z₂ := fun h => hnadj₁ (h ▸ hadj₂₁)
  have hzfz₁ : zf ≠ z₁ := fun h => hnadj₁ (h ▸ hcf y₁ hy₁Y)
  have hzfz₂ : zf ≠ z₂ := fun h => hnadj₂ (h ▸ hcf y₂ hy₂Y)
  have hnadjf₁ : ¬ G.Adj zf z₁ := not_adj_of_disjointEdges hef he₁ hdisj₁
  have hnadjf₂ : ¬ G.Adj zf z₂ := not_adj_of_disjointEdges hef he₂ hdisj₂
  have hadjz : G.Adj z₂ z₁ := (adj_of_meetEdges he₁ he₂ hz₁z₂ hmeet).symm
  have hRpath : IsPathFrom Gᶜ [z₂, zf, z₁] z₂ z₁ :=
    ⟨isPathList_three
      ((SimpleGraph.compl_adj G z₂ zf).mpr ⟨hzfz₂.symm, fun h => hnadjf₂ h.symm⟩)
      ((SimpleGraph.compl_adj G zf z₁).mpr ⟨hzfz₁, hnadjf₁⟩)
      (fun h => h.2 hadjz) hz₁z₂.symm, rfl, rfl⟩
  have hdisjQ : ∀ x ∈ Q, x ∉ [z₂, zf, z₁] := by
    intro x hx hmem
    have hxY : x ∈ Y := (hQY x).mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hz₂Y hxY
    · exact hzfY hxY
    · exact hz₁Y hxY
  have hcross := cross_compl_adj_iff hQY hc₁ hc₂ hcf hnadj₁ hnadj₂
    hz₁ny₁ hz₂ny₂ hz₁z₂ hzfz₁ hzfz₂
  have hQlen : 2 ≤ Q.length := two_le_length_of_isAntipathFrom hQ hy
  have hhole : IsHoleList Gᶜ (Q ++ [z₂, zf, z₁]) :=
    glue_hole hQ hRpath hdisjQ hcross (by simp only [List.length_cons, List.length_nil]; omega)
  have heven := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at heven
  rw [Nat.even_iff] at heven
  rw [pathLength, Nat.odd_iff] at hQodd
  omega

end PaperLib.PerfectGraph
