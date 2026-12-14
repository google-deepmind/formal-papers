/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortPaths.CommonNonneighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An adjacent pair gives the third outcome

When the paths of the knot have length one, the third outcome of the attachment theorem for knots is
found as a pair of adjacent vertices `f₁, f₂` of `F`. The vertex `f₁` copies one end of a path `P`
of the knot and `f₂` copies the other end, on the other path and on both antipaths. On `P` itself
each of them sees at most the end it copies. This file defines this pattern as `AdjacentCopyPair`
and shows that it gives the third outcome, with the edge `f₁f₂` as an odd path. It also defines
`AntipathEndPair`, a pair of adjacent vertices of `F` that in the complement see exactly one end of
each antipath. When no vertex of `P₁` or `P₂` has a neighbour in `F`, such a pair is an
`AdjacentCopyPair`.

## Main definitions

* `AdjacentCopyPair`: two adjacent vertices that copy the ends of a path
* `AntipathEndPair`: two adjacent vertices that see one end of each antipath in the complement

## Main results

* `knotAttachmentOutcome_of_adjacentCopyPair`: the third outcome
* `adjacentCopyPair_of_antipathEndPair`: the complement pattern gives a copy pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- For some path `P` of the knot from `a` to `b`, with `P'` the other path, there are adjacent
vertices `f₁, f₂ ∈ F` with these properties. In `P' ∪ Q₁ ∪ Q₂`, the vertex `f₁` has the same
neighbours as `a` and `f₂` has the same neighbours as `b`. On `P`, the only possible neighbour of
`f₁` is `a` and the only possible neighbour of `f₂` is `b`. -/
@[expose] def AdjacentCopyPair (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ : V) (F : Set V) : Prop :=
  ∃ (a b : V) (P P' : List V),
    ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
      (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
    ∃ f₁ ∈ F, ∃ f₂ ∈ F, G.Adj f₁ f₂ ∧
      (∀ w ∈ ({v | v ∈ P'} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂} : Set V),
        (G.Adj f₁ w ↔ G.Adj a w)) ∧
      (∀ w ∈ ({v | v ∈ P'} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂} : Set V),
        (G.Adj f₂ w ↔ G.Adj b w)) ∧
      (∀ w ∈ P, G.Adj f₁ w → w = a) ∧ (∀ w ∈ P, G.Adj f₂ w → w = b)

/-- There are adjacent vertices `f₁, f₂ ∈ F` such that, in the complement, the only neighbour of
`f₁` on `Q₁` is `x₁` and the only neighbour of `f₂` on `Q₁` is `y₁`. On `Q₂`, the only neighbours of
`f₁` and `f₂` in the complement are `x₂` and `y₂`, in one order or the other. -/
@[expose] def AntipathEndPair (G : SimpleGraph V) (Q₁ Q₂ : List V)
    (x₁ y₁ x₂ y₂ : V) (F : Set V) : Prop :=
  ∃ f₁ ∈ F, ∃ f₂ ∈ F, G.Adj f₁ f₂ ∧
    (∀ w ∈ Q₁, Gᶜ.Adj f₁ w ↔ w = x₁) ∧
    (∀ w ∈ Q₁, Gᶜ.Adj f₂ w ↔ w = y₁) ∧
    (((∀ w ∈ Q₂, Gᶜ.Adj f₁ w ↔ w = x₂) ∧
      (∀ w ∈ Q₂, Gᶜ.Adj f₂ w ↔ w = y₂)) ∨
     ((∀ w ∈ Q₂, Gᶜ.Adj f₁ w ↔ w = y₂) ∧
      (∀ w ∈ Q₂, Gᶜ.Adj f₂ w ↔ w = x₂)))

/-- An `AdjacentCopyPair` for `F` gives `KnotAttachmentOutcome` for `F`, through its third outcome
with the path `f₁-f₂`. -/
theorem knotAttachmentOutcome_of_adjacentCopyPair {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V}
    (h : AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  obtain ⟨a, b, P, P', hchoice, f₁, hf₁, f₂, hf₂, hadj, hsame₁, hsame₂, hP₁, hP₂⟩ := h
  refine Or.inr (Or.inr (Or.inl ⟨a, b, P, P', hchoice, [f₁, f₂], f₁, f₂,
    ⟨isPathList_pair hadj, rfl, rfl⟩, ?_, ?_, hsame₁, hsame₂, ?_, ?_⟩))
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [hf₁, hf₂]
  · exact ⟨0, rfl⟩
  · intro v hv
    simp [interior] at hv
  · intro v hv w hw h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl, hP₁ w hw h⟩
    · exact Or.inr ⟨rfl, hP₂ w hw h⟩

/-- A private neighbour in the complement is the unique non-neighbour in the graph. -/
private theorem adj_iff_ne {G : SimpleGraph V} {K F : Set V} (hF : F ⊆ Kᶜ)
    {f x : V} (hf : f ∈ F) {Q : List V} (hQ : ∀ w ∈ Q, w ∈ K)
    (h : ∀ w ∈ Q, Gᶜ.Adj f w ↔ w = x) :
    ∀ w ∈ Q, G.Adj f w ↔ w ≠ x := by
  intro w hw
  have hne : f ≠ w := fun he => hF hf (he ▸ hQ w hw)
  have hh := h w hw
  rw [G.compl_adj, and_iff_right hne] at hh
  exact not_iff_not.mp (by simpa only [not_not] using hh)

/-- From a two-clause non-adjacency description between an antipath `Q` and a pair of path ends
`{a, b}`, the vertex `a` is adjacent to every vertex of `Q` except its unique non-neighbour `z`. -/
private theorem adj_pathEnd_iff_ne {G : SimpleGraph V} {Q : List V} {a b z z' : V} (hab : a ≠ b)
    (hn : ∀ w ∈ Q, ∀ u ∈ ({a, b} : Set V), ¬ G.Adj w u ↔ (u = a ∧ w = z) ∨ (u = b ∧ w = z')) :
    ∀ w ∈ Q, G.Adj a w ↔ w ≠ z := by
  intro w hw
  have h := hn w hw a (by simp)
  simp only [true_and, hab, false_and, or_false] at h
  rw [G.adj_comm]
  exact not_iff_not.mp (by simpa only [not_not] using h)

/-- From a two-clause non-adjacency description between an antipath `Q` and a pair of path ends
`{a, b}`, the vertex `b` is adjacent to every vertex of `Q` except its unique non-neighbour `z'`. -/
private theorem adj_pathEnd_right_iff_ne {G : SimpleGraph V} {Q : List V} {a b z z' : V}
    (hab : a ≠ b)
    (hn : ∀ w ∈ Q, ∀ u ∈ ({a, b} : Set V), ¬ G.Adj w u ↔ (u = a ∧ w = z) ∨ (u = b ∧ w = z')) :
    ∀ w ∈ Q, G.Adj b w ↔ w ≠ z' := by
  intro w hw
  have h := hn w hw b (by simp)
  simp only [hab.symm, false_and, false_or, true_and] at h
  rw [G.adj_comm]
  exact not_iff_not.mp (by simpa only [not_not] using h)

/-- Let `F` lie outside the vertex set `K` of a knot, and suppose every vertex of `P₁` and `P₂` lies
in `nonAttachments G K F`. Then an `AntipathEndPair` for `F` is an `AdjacentCopyPair` for `F`. -/
theorem adjacentCopyPair_of_antipathEndPair {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K F : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) (hF : F ⊆ Kᶜ)
    (hPcommon : ({v | v ∈ P₁} ∪ {v | v ∈ P₂} : Set V) ⊆ nonAttachments G K F)
    (hpairs : AntipathEndPair G Q₁ Q₂ x₁ y₁ x₂ y₂ F) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  obtain ⟨_, _, _, _, _, _, l1, l2, _, _, hanti, _, _, _, _, _, n11, n12, n21, n22⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have ha1 := (isPathFrom_ends_mem hP₁).1
  have hb1 := (isPathFrom_ends_mem hP₁).2
  have ha2 := (isPathFrom_ends_mem hP₂).1
  have hb2 := (isPathFrom_ends_mem hP₂).2
  have hab1 := isPathFrom_ends_ne hP₁ l1
  have hab2 := isPathFrom_ends_ne hP₂ l2
  have hQ1K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun _ hw => Or.inl (Or.inr hw)
  have hQ2K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun _ hw => Or.inr hw
  have hfP : ∀ f ∈ F, ∀ w ∈ ({v | v ∈ P₁} ∪ {v | v ∈ P₂} : Set V), ¬ G.Adj f w := by
    intro f hf w hw h
    exact ((hPcommon hw).2 f hf).2 h.symm
  have hn11a := adj_pathEnd_iff_ne hab1 n11
  have hn11b := adj_pathEnd_right_iff_ne hab1 n11
  have hn12a := adj_pathEnd_iff_ne hab1 n12
  have hn12b := adj_pathEnd_right_iff_ne hab1 n12
  have hn21a := adj_pathEnd_iff_ne hab2 n21
  have hn21b := adj_pathEnd_right_iff_ne hab2 n21
  have hn22a := adj_pathEnd_iff_ne hab2 n22
  have hn22b := adj_pathEnd_right_iff_ne hab2 n22
  obtain ⟨f₁, hf₁, f₂, hf₂, hadj, hq11, hq12, hq2⟩ := hpairs
  have hq11' := adj_iff_ne hF hf₁ hQ1K hq11
  have hq12' := adj_iff_ne hF hf₂ hQ1K hq12
  rcases hq2 with ⟨hq21, hq22⟩ | ⟨hq21, hq22⟩
  · have hq21' := adj_iff_ne hF hf₁ hQ2K hq21
    have hq22' := adj_iff_ne hF hf₂ hQ2K hq22
    refine ⟨b₁, a₁, P₁, P₂, Or.inr (Or.inl rfl), f₁, hf₁, f₂, hf₂, hadj, ?_, ?_, ?_, ?_⟩
    · rintro w ((hw | hw) | hw)
      · exact iff_of_false (hfP f₁ hf₁ w (Or.inr hw)) (hanti hb1 hw)
      · exact (hq11' w hw).trans (hn11b w hw).symm
      · exact (hq21' w hw).trans (hn12b w hw).symm
    · rintro w ((hw | hw) | hw)
      · exact iff_of_false (hfP f₂ hf₂ w (Or.inr hw)) (hanti ha1 hw)
      · exact (hq12' w hw).trans (hn11a w hw).symm
      · exact (hq22' w hw).trans (hn12a w hw).symm
    · exact fun w hw h => (hfP f₁ hf₁ w (Or.inl hw) h).elim
    · exact fun w hw h => (hfP f₂ hf₂ w (Or.inl hw) h).elim
  · have hq21' := adj_iff_ne hF hf₁ hQ2K hq21
    have hq22' := adj_iff_ne hF hf₂ hQ2K hq22
    refine ⟨b₂, a₂, P₂, P₁, Or.inr (Or.inr (Or.inr rfl)),
      f₁, hf₁, f₂, hf₂, hadj, ?_, ?_, ?_, ?_⟩
    · rintro w ((hw | hw) | hw)
      · exact iff_of_false (hfP f₁ hf₁ w (Or.inl hw)) (fun h => hanti hw hb2 h.symm)
      · exact (hq11' w hw).trans (hn21b w hw).symm
      · exact (hq21' w hw).trans (hn22b w hw).symm
    · rintro w ((hw | hw) | hw)
      · exact iff_of_false (hfP f₂ hf₂ w (Or.inl hw)) (fun h => hanti hw ha2 h.symm)
      · exact (hq12' w hw).trans (hn21a w hw).symm
      · exact (hq22' w hw).trans (hn22a w hw).symm
    · exact fun w hw h => (hfP f₁ hf₁ w (Or.inr hw) h).elim
    · exact fun w hw h => (hfP f₂ hf₂ w (Or.inr hw) h).elim

end PaperLib.PerfectGraph
